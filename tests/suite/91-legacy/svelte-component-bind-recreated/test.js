import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.switch', 'legacy.props.bind'],
	description: 'A binding on svelte:component is established for each new instance (ported from runtime-legacy/dynamic-component-bindings-recreated)',
	kind: 'runtime',
	html: '<p>green one</p><button>g</button><button>swap</button><span>one</span>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>green one!</p><button>g</button><button>swap</button><span>one!</span>');
		target.querySelectorAll('button')[1].click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>red one!</p><button>swap</button><span>one!</span>');
		target.querySelector('button').click();
		flushSync();
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>green one!!</p><button>g</button><button>swap</button><span>one!!</span>');
	}
});
