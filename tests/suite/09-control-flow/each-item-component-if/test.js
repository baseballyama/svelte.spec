import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.item.reactive', 'if.update.switch'],
	description: 'When an element of an unkeyed each block becomes null, an if block in a component of that item removes its branch without reading the new value (svelte test block-dependency-sequence)',
	kind: 'runtime',
	html: '<div>5</div><div>5</div><div>3</div><button>null</button><button>string</button>',

	test({ target, assert, flushSync }) {
		const [nul, str] = target.querySelectorAll('button');
		str.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div>5</div><div>5</div><div>3</div><button>null</button><button>string</button>');
		nul.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div>5</div><div></div><div>3</div><button>null</button><button>string</button>');
	}
});
