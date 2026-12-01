<script module lang="ts">
	export type { Missing } from './does-not-exist.js';
</script>

<script lang="ts">
	import type { Missing } from './does-not-exist.js';
	import { type Side } from './side.js';
	import { type Other, value } from './value.js';
	let x: Missing | Side | Other | undefined;
</script>

<p>{value}{String(x)}</p>
