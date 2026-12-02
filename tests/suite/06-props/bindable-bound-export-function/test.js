import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.bound.write', 'bindable.bound.read', 'props.decl.rename'],
	description: 'A renamed bindable prop whose prop name is also the name of an exported function writes back when the child, the export or an element binding in the parent changes it (ported from runtime-runes/bindable-prop-and-export)',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>true</button><button>true</button><input type="checkbox" />',
	ssrHtml: '<button>true</button><button>true</button><input type="checkbox" checked="" />',

	test({ target, assert, flushSync }) {
		const [btn1, btn2] = target.querySelectorAll('button');
		const input = target.querySelector('input');
		btn1.click();
		flushSync();
		assert.deepEqual([btn1.textContent, btn2.textContent, input.checked], ['false', 'false', false]);
		btn2.click();
		flushSync();
		assert.deepEqual([btn1.textContent, btn2.textContent, input.checked], ['true', 'true', true]);
		input.click();
		flushSync();
		assert.deepEqual([btn1.textContent, btn2.textContent, input.checked], ['false', 'false', false]);
	}
});
