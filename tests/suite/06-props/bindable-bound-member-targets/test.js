import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.bound.write', 'bindable.unbound.local', 'props.decl.rename'],
	description: 'A renamed bindable prop bound to a state variable or to a member of a state object writes back; without bind: the update stays local (ported from runtime-runes/props-bound and props-alias)',
	kind: 'runtime',
	html: '<p>0 0 0 0</p><button>0</button><button>0</button><button>0</button><button>0</button>',

	test({ target, assert, flushSync }) {
		for (const button of target.querySelectorAll('button')) button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1 1 0 0</p><button>1</button><button>1</button><button>1</button><button>1</button>');
	}
});
