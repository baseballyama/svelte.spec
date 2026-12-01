import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.key.volatile'],
	description: 'A key that is NaN each time is stable (SameValueZero), so no each_key_volatile is thrown in development mode (reference bug: compared with !==)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	html: '<output><span>NaN</span><span>1</span></output>'
});
