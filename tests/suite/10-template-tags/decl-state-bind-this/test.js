import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.state'],
	description: 'A state declared by a declaration tag can be the target of bind:this, separately for each item (ported from runtime-runes/declaration-tags-each)',
	kind: 'runtime',
	html: '<button>0</button><button>click other</button><button>0</button><button>click other</button>',

	test({ target, assert, flushSync }) {
		const buttons = target.querySelectorAll('button');
		buttons[3].click();
		flushSync();
		buttons[3].click();
		flushSync();
		buttons[1].click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>click other</button><button>2</button><button>click other</button>');
	}
});
