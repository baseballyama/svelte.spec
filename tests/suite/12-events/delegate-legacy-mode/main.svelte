<script>
	let section;
	import { onMount } from 'svelte';
	onMount(() => {
		section.addEventListener('click', () => console.log('native'));
	});
</script>

<section bind:this={section} onclick={() => console.log('section')}>
	<div onclickcapture={() => console.log('capture')} onclick={() => console.log('div')}>
		<button onclick={() => console.log('a')}>a</button>
		<button onclick={(e) => { console.log('b'); e.stopPropagation(); }}>b</button>
	</div>
</section>
