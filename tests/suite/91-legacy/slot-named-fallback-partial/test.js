import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.fallback', 'legacy.slot.named', 'legacy.fragment.slot'],
	description: 'Each slot that the parent does not fill renders its own fallback; white space around a named slot does not fill the default slot',
	kind: 'runtime',
	html: '<header>no header</header><main>no body</main><footer>F</footer>'
});
