<script>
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
	function fade() {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

{#if show}<p out:fade>{setup()}</p>{/if}
<button onclick={() => (show = false)}>hide</button>
<button onclick={() => count++}>count</button>
