<script>
	import { getAbortSignal } from 'svelte';

	let show = $state(true);

	function setup() {
		$effect.pre(() => {
			getAbortSignal().addEventListener('abort', () => console.log('aborted'));
		});
		return '';
	}
</script>

{#if show}{setup()}{/if}
<button onclick={() => (show = false)}>hide</button>
