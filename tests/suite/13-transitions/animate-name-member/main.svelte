<script>
	/** @param {string} name */
	const make = (name) => (/** @type {Element} */ node) => {
		console.log(`${name} ${node.textContent}`);
		return {};
	};

	const one = { b: make('one.b'), c: { 'c-d': make('one.c.c-d') } };
	const two = { b: make('two.b'), c: { 'c-d': make('two.c.c-d') } };

	let which = $state('one');
	let fns = $derived(which === 'one' ? one : two);
	let items = $state([1, 2]);
</script>

<button onclick={() => items.reverse()}>reverse</button>
<button onclick={() => (which = 'two')}>switch</button>

<ul>{#each items as item (item)}<li animate:fns.b>{item}</li>{/each}</ul>
<ul>{#each items as item (item)}<li animate:fns.c.c-d>{item}</li>{/each}</ul>
<ul>{#each items as item (item)}<li animate:fns?.b>{item}</li>{/each}</ul>
