import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.expr.any-expression"],
	description: "Any ECMAScript expression can be a template expression, including a sequence expression",
	kind: 'runtime',
	html: "<p>second</p><p>arrow</p><p>t2</p><p>x|y1</p><p>none</p><p>true</p><p>class</p><p>function</p><p>2</p><p>1</p>",
	warnings: ["perf_avoid_inline_class"]
});
