<script module>
	let shared = 0;
</script>

<script>
	let state = $state(0);
	let plain = 0;
	function fn() { return 'fn'; }
	const show = () => console.log(state + ' ' + plain + ' ' + shared + ' ' + typeof fn);
	const inScript = () => {
		console.log((state = 5));
		console.log((state += 2));
		console.log(state++);
		console.log(++state);
		console.log((plain = shared = 7));
		console.log(plain--);
		console.log((fn = 'assigned'));
		show();
	};
	const reset = () => { state = plain = shared = 0; };
</script>

<p>{state}</p>
<button onclick={inScript}>script</button>
<button onclick={reset}>reset</button>
<button onclick={() => {
	console.log((state = 5));
	console.log((state += 2));
	console.log(state++);
	console.log(++state);
	console.log((plain = shared = 7));
	console.log(plain--);
	console.log((fn = 'assigned'));
	show();
}}>template</button>
{let declared = $state('d')}
{#each ['x'] as item}
	{let nested = $state('n')}
	<button onclick={() => { state++; nested += item; declared = nested + state; console.log(declared); show(); }}>{nested}{declared}{state}</button>
	<button onclick={() => { const state = 'local'; const assign = (plain) => (plain = plain + state); console.log(assign('p')); show(); }}>shadowed</button>
{/each}
