<script module>
	import './setup.js';
	console.log(specGlobal);
	const inModule = () => specGlobal;
</script>

<script>
	let n = $state(0);
	const seen = specGlobal + ' in the script';
	const read = (own) => own + specGlobal;
</script>

{#key n}
	<p title={specGlobal}>{specGlobal} {seen} {read('own ')} {typeof specGlobal}</p>
	{#each ['item'] as specGlobal}<p>{specGlobal} {inModule()}</p>{/each}
{/key}
<button onclick={() => { specGlobal = specGlobal + '!'; n++; console.log(specGlobal); console.log(inModule()); }}>{n}</button>
<button onclick={() => { specCount += 2; specCount++; console.log(specCount--); console.log(specCount); }}>count</button>
