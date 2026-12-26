<script module>
	let shared = null;
</script>

<script>
	let state = $state(0);
	let empty = $state();
	let plain = 0;
	const show = () => console.log(state + ' ' + empty + ' ' + plain + ' ' + shared);
	const inScript = () => {
		console.log((state ||= 3));
		console.log((state ||= 4));
		console.log((state &&= 5));
		console.log((state -= 1));
		console.log((empty ??= 'filled'));
		console.log((empty ??= 'again'));
		console.log((plain &&= 'never'));
		console.log((shared ||= 'shared'));
		[state, plain] = [plain, state];
		console.log(state + ' ' + plain);
		({ state, other: plain } = { state: plain, other: shared });
		show();
	};
	const reset = () => { state = plain = 0; empty = undefined; shared = null; };
</script>

<p>{state} {empty}</p>
<button onclick={inScript}>script</button>
<button onclick={reset}>reset</button>
<button onclick={() => {
	console.log((state ||= 3));
	console.log((state ||= 4));
	console.log((state &&= 5));
	console.log((state -= 1));
	console.log((empty ??= 'filled'));
	console.log((empty ??= 'again'));
	console.log((plain &&= 'never'));
	console.log((shared ||= 'shared'));
	[state, plain] = [plain, state];
	console.log(state + ' ' + plain);
	({ state, other: plain } = { state: plain, other: shared });
	show();
}}>template</button>
{#each ['x'] as item}
	{let state = $state('own')}
	{let empty = $state(null)}
	<button onclick={() => {
		empty ??= item;
		[state, empty] = [empty, state];
		plain ||= state;
		show();
	}}>{state} {empty}</button>
{/each}
