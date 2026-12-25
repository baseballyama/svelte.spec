<script>
	let show = $state(false);
	const t = () => (console.log('instance'), { duration: 0 });
	const open = () => (show = true);
</script>

<button onclick={open}>open</button>
{#each [() => (console.log('inner'), { duration: 0 })] as t}{#if show}<p transition:t>p</p>{/if}{/each}
