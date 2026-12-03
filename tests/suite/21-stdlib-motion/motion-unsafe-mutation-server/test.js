import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.unsafe-mutation.server"],
	description: "On the server, set and the accessor setters of a Spring or Tween created outside a derived, called while the derived is evaluated, do not throw and take effect (instant Spring set, Tween with duration 0)",
	compileOptions: { runes: true },
	html: "<p>1 0.5 0.5 0.5</p><p>3</p>",
	kind: "ssr",
});
