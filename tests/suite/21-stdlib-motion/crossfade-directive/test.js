import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.transition.crossfade.directive"],
	description: "out:send and in:receive with the same key in one flush use the counterpart configuration; a lone element uses the fallback",
	modes: ["client","server","hydrate"],
	html: "<button>swap</button><button>hide</button><p id=\"a\">a</p>",
	kind: "runtime",
	test({ target, assert, flushSync, raf, window }) {
		const proto = window.Element.prototype;
		const original = proto.getBoundingClientRect;
		proto.getBoundingClientRect = function () {
			const x = this.id === 'a' ? 0 : 30;
			const y = this.id === 'a' ? 0 : 40;
			return { left: x, top: y, width: 10, height: 10, right: x + 10, bottom: y + 10, x, y };
		};
		try {
			const [swap, hide] = target.querySelectorAll('button');
			swap.click();
			flushSync();
			const a = target.querySelector('#a');
			const b = target.querySelector('#b');
			assert.ok(a && b, 'both elements are in the document');
			raf.tick(100);
			// the CSSOM serializes \`top left\` as \`left top\`
			assert.equal(a.style.transformOrigin, 'left top');
			assert.equal(b.style.transformOrigin, 'left top');
			assert.match(a.style.transform, /translate\(/);
			assert.match(b.style.transform, /translate\(/);
			raf.tick(201);
			assert.equal(target.querySelector('#a'), null);

			hide.click();
			flushSync();
			raf.tick(250);
			assert.equal(b.style.transformOrigin, '');
			// the fallback outro (duration 100) started at time 201; the exact frame timing is owned by the transitions chapter
			const opacity = Number(b.style.opacity);
			assert.ok(opacity > 0.4 && opacity < 0.6, 'fallback outro opacity ' + opacity);
			raf.tick(302);
			assert.htmlEqual(target.innerHTML, '<button>swap</button><button>hide</button>');
		} finally {
			proto.getBoundingClientRect = original;
		}
	},
});
