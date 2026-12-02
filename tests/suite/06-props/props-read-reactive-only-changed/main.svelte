<script>
	import Item from './Item.svelte';

	let activeIndex = $state(0);
</script>

<button onclick={() => (activeIndex = 1)}>select 1</button>
<Item active={activeIndex == 0} />
<Item active={activeIndex == 1} />
<Item active={activeIndex == 2} />
