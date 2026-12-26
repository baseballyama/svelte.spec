<script module lang="ts">
	export type { A } from './a.js';
	export type * from './b.js';
	export type * as C from './c.js';
	export { type D, type D2 as E } from './d.js';
	export { type F, x as f } from './f.js';
	export * from './g.js';
	export * as h from './h.js';
	export { x as i } from './i.js';
	type J = 1;
	export type { J };
	export { type J as K };
</script>

<script lang="ts">
	import { loaded } from './loaded.js';
</script>

<p>{loaded.join(',')}</p>
