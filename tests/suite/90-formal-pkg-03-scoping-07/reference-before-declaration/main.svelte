<script module>
	const early = () => shared;
	try { console.log(shared); } catch (e) { console.log(e.name); }
	let shared = 'module';
	console.log(early());
</script>

<script>
	const read = () => typeof missing + ' ' + count + ' ' + late;
	console.log(double('a'));
	console.log(late);
	try { console.log(read()); } catch (e) { console.log(e.name); }
	try { count = 5; } catch (e) { console.log(e.name); }
	let count = $state(1);
	var late = 'late';
	console.log(read());
	count = 2;
	console.log(read());
	function double(x) { return x + x; }
</script>

<p>{after}</p>
{@render row('x')}
{#snippet row(v)}<i>{v}{count}{inner}</i>{@const inner = v + after}{/snippet}
{const after = 'after'}
<button onclick={() => { count++; console.log(read()); }}>{count}</button>
