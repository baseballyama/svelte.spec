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
	$effect(() => log(() => 'keys:' + [...getAllContexts().keys()].join(',')));
	$effect(() => log(() => 'keys:' + [...getAllContexts().keys()].join(',')));
</script>

<button onclick={() => log(() => 'keys:' + [...getAllContexts().keys()].join(','))}>all</button>
<button onclick={() => log(() => 'keys:' + [...getAllContexts().keys()].join(','))}>all</button>
