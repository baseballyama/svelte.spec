<svelte:options runes />

<script>
	import { get } from './run.js';
	import { vars } from './state.svelte.js';
	get(35, 'b');
	export function x() {
		return vars[1];
	}
</script>

{vars[0]};{vars[0]};
