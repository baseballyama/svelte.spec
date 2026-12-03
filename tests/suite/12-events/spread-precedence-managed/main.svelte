<script>
	const spread = (id) => ({
		onping: () => console.log(id, 'spread'),
		onclickcapture: () => console.log(id, 'spread capture')
	});
</script>

<p id="a" onping={() => console.log('a', 'attribute')} onclickcapture={() => console.log('a', 'attribute capture')} {...spread('a')}></p>
<p id="b" {...spread('b')} onping={() => console.log('b', 'attribute')} onclickcapture={() => console.log('b', 'attribute capture')}></p>
<svelte:element this="p" id="c" onping={() => console.log('c', 'attribute')} {...spread('c')}></svelte:element>
<svelte:element this="p" id="d" {...spread('d')} onping={() => console.log('d', 'attribute')}></svelte:element>
