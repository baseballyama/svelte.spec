<script>
	let state$ = $state('a');
	let derived$ = $derived(state$ + 'b');
	let raw = $state.raw('c');
	let by = $derived.by(() => raw + 'd');
	let { p = 'e' } = $props();
	const tracking = $effect.tracking();
	function f(props) {
		let state = 'f', derived = state;
		{
			const effect = derived;
			return effect + props;
		}
	}
</script>

{#each ['i'] as state}<p>{state$} {derived$} {raw} {by} {p} {tracking} {f('g')} {state}</p>{/each}
