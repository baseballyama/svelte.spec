import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.component'],
	description: 'When the bound instance is destroyed, the binding is set to null; a new instance is bound again',
	kind: 'runtime',
	ssrHtml: '<button>toggle</button><p>child</p><span></span>',
	html: '<button>toggle</button><p>child</p><span>child</span>',

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><span>null</span>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>child</p><span>child</span>');
	}
});
