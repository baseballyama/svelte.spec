<script>
	let items = $state([{ src: 'a.png' }, { src: 'b.png' }]);
</script>

{#each items as item, i}<img src={item.src} bind:this={items[i].img} alt="slide {i}" />{/each}
<p>{items.map((item) => item.img?.getAttribute('src')).join(',')}</p>
