import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.no-proxy'],
	description: 'The value of a derived is not proxied: a property of the returned plain object with a getter and a setter that read and write state behaves as the accessors define (ported from runtime-runes/derived-proxy)',
	kind: 'runtime',
	html: '<button>0 / 0</button><button>0 / 0</button>',
	test({ assert, target, flushSync }) {
		const [btn1, btn2] = target.querySelectorAll('button');
		btn1.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1 / 2</button><button>1 / 2</button>');
		btn2.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2 / 4</button><button>2 / 4</button>');
	}
});
