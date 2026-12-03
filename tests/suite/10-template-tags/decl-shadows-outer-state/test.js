import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.scope', 'decl.state'],
	description: 'A declaration tag in a block shadows a reassigned state variable of the instance script with its own state (ported from runtime-runes/declaration-tag-shadows-reassigned-state)',
	kind: 'runtime',
	html: '<button>0</button><p>9</p><button>inner</button>',

	test({ target, assert, flushSync }) {
		const [outer, inner] = target.querySelectorAll('button');
		outer.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><p>9</p><button>inner</button>');
		inner.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><p>19</p><button>inner</button>');
	}
});
