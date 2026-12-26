{@render chosen('before')}

<script module>
	let shadowed = 'module';
	const inModule = () => typeof shadowed;
</script>

<script>
	console.log(typeof first + ' ' + typeof second + ' ' + typeof shadowed + ' ' + inModule());
	let word = $state('word');
	let chosen = $state(first);
	const same = () => typeof chosen + typeof second;
	function pick(x) { chosen = x; }
	console.log(same());
</script>

{#snippet first(x)}<p>first {x} {word}</p>{/snippet}
{#snippet second(x)}<div>second {x} {word}{@render first('nested')}</div>{/snippet}
{#snippet shadowed(x)}<p>{x} {word} {typeof shadowed}</p>{/snippet}
<button onclick={() => pick(second)}>second</button>
<button onclick={() => pick(shadowed)}>shadowed</button>
<button onclick={() => (word += '!')}>word</button>
