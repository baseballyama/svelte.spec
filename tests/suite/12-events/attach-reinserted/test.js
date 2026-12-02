import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attach.timing', 'event.attach.delegated', 'event.attach.direct'],
	description: 'An element created after mount by an if block receives events after the next flush; after it is removed and created again, the new element receives each event once',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button class="toggle">toggle</button><button class="inc">inc</button>',
	test({ target, assert, logs, flushSync, window }) {
		const toggle = target.querySelector('.toggle');
		const fire = () => {
			target.querySelector('.inner').click();
			target.querySelector('p').dispatchEvent(new window.Event('ping'));
		};
		toggle.click();
		flushSync();
		fire();
		toggle.click();
		flushSync();
		assert.equal(target.querySelector('.inner'), null);
		target.querySelector('.inc').click();
		toggle.click();
		flushSync();
		fire();
		assert.deepEqual(logs, [['click', 0], ['ping', 0], ['click', 1], ['ping', 1]]);
	}
});
