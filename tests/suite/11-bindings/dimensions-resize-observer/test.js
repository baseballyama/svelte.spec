import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.dimensions.resize-observer', 'bind.server.omitted'],
	description: 'contentRect, contentBoxSize, borderBoxSize and devicePixelContentBoxSize are written with the corresponding property of the resize observer entry, observed with the content-box, content-box, border-box and device-pixel-content-box options; nothing is written before a notification (setup.js mocks ResizeObserver)',
	kind: 'runtime',
	ssrHtml: '<div id="a"></div><output>["?","?","?","?"]</output>',

	test({ target, assert, flushSync }) {
		const [div] = target.querySelectorAll('div');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, '["?","?","?","?"]');

		const entry = {
			target: div,
			contentRect: { width: 1 },
			contentBoxSize: [{ inlineSize: 2 }],
			borderBoxSize: [{ inlineSize: 3 }],
			devicePixelContentBoxSize: [{ inlineSize: 4 }]
		};
		const boxes = [];
		for (const observer of globalThis.__spec_resize_observers) {
			if (observer.targets.has(div)) {
				boxes.push(observer.targets.get(div).box);
				observer.callback([entry], observer);
			}
		}
		flushSync();
		assert.deepEqual(boxes.sort(), ['border-box', 'content-box', 'device-pixel-content-box']);
		assert.equal(
			output.textContent,
			JSON.stringify([entry.contentRect, entry.contentBoxSize, entry.borderBoxSize, entry.devicePixelContentBoxSize])
		);
	}
});
