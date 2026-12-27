<script>
	import Hider from './Hider.svelte';

	let show = $state(true);
	let count = $state(0);

	function setup() {
		$effect.root(() => {
			$effect(() => {
				console.log(count);
			});
		});
		return '';
	}
</script>

<Hider {count} hide={() => (show = false)} />
{#if show}{setup()}{/if}
<button onclick={() => count++}>count</button>
