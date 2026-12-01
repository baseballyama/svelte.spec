import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.server", "render.server"],
	description: "Server rendering outputs the snippet body with the argument values, defaults and destructuring",
	kind: "ssr",
	html: "<p>xBx!</p><p>yzw</p>"
});
