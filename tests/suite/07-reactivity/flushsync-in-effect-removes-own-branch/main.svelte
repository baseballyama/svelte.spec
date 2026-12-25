<script>
	import { flushSync } from 'svelte';

	let show = $state(true);
	let go = $state(false);

	function setup() {
		$effect(() => {
			if (!go) return;
			show = false;
			flushSync();
			console.log(document.querySelector('p') === null);
		});
		return '';
	}
</script>

{#if show}<p>{setup()}</p>{/if}
<button onclick={() => (go = true)}>go</button>
