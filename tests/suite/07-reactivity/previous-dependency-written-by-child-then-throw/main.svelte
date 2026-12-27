<script>
	let step = $state(0);
	let caught = $state(0);
	let first = true;

	function setup() {
		$effect.root(() => {
			$effect(() => {
				console.log('run');
				if (first) {
					first = false;
					step;
					return;
				}
				$effect.pre(() => {
					step = 10;
				});
				throw new Error('boom');
			});
		});
		return '';
	}
</script>

<svelte:boundary onerror={() => {}}>
	{setup()}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<button onclick={() => step++}>step</button>
