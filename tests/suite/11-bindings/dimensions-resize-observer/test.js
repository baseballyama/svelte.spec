import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.dimensions.resize-observer', 'bind.server.omitted'],
	description: 'contentRect and contentBoxSize are written from the observer with the content-box option, borderBoxSize from the border-box observer and devicePixelContentBoxSize from the device-pixel-content-box observer, each with the corresponding property of the entry; nothing is written before a notification (setup.js mocks ResizeObserver)',
	kind: 'runtime',
	ssrHtml: '<div id="a"></div><output>["?","?","?","?"]</output>',

	test({ target, assert, flushSync }) {
		const [div] = target.querySelectorAll('div');
		const [output] = target.querySelectorAll('output');
		const state = () => JSON.parse(output.textContent);
		assert.deepEqual(state(), ['?', '?', '?', '?']);

		const observers = (box) =>
			globalThis.__spec_resize_observers.filter(
				(observer) => observer.targets.has(div) && observer.targets.get(div).box === box
			);
		const notify = (box, entry) => {
			const list = observers(box);
			assert.equal(list.length, 1, box);
			list[0].callback([{ target: div, ...entry }], list[0]);
			flushSync();
		};

		notify('content-box', { contentRect: { width: 1 }, contentBoxSize: [{ inlineSize: 2 }] });
		assert.deepEqual(state(), [{ width: 1 }, [{ inlineSize: 2 }], '?', '?']);

		notify('border-box', { borderBoxSize: [{ inlineSize: 3 }] });
		assert.deepEqual(state(), [{ width: 1 }, [{ inlineSize: 2 }], [{ inlineSize: 3 }], '?']);

		notify('device-pixel-content-box', { devicePixelContentBoxSize: [{ inlineSize: 4 }] });
		assert.deepEqual(state(), [{ width: 1 }, [{ inlineSize: 2 }], [{ inlineSize: 3 }], [{ inlineSize: 4 }]]);
	}
});
