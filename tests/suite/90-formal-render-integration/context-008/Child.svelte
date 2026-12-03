<script>
	import { setContext, getContext, hasContext, getAllContexts } from 'svelte';
	const show = (v) => (v === undefined ? 'undefined' : String(v));
	// logs the result of a context function, or `error` when it throws lifecycle_outside_component
	const log = (f) => {
		try {
			console.log(f());
		} catch (e) {
			console.log(String(e?.message).includes('lifecycle_outside_component') ? 'error' : 'other error');
		}
	};
	$effect(() => log(() => show(getContext('a'))));
	$effect(() => log(() => 'keys:' + [...getAllContexts().keys()].join(',')));
	$effect(() => log(() => show(getContext('a'))));
</script>

<button onclick={() => log(() => 'ret ' + setContext('c', 49))}>set c 49</button>
<button onclick={() => log(() => 'ret ' + setContext('a', 37))}>set a 37</button>
