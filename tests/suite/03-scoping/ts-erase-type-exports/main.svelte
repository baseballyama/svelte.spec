<script module lang="ts">
	export type * from './side-a.js';
	export type * as NS from './side-b.js';
	export { type X } from './side-c.js';
	export { type Y, z } from './z.js';
</script>

<p>x</p>
