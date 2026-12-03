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
	log(() => show(getContext('b')));
	log(() => 'keys:' + [...getAllContexts().keys()].join(','));
	$effect(() => log(() => 'ret ' + setContext('a', 31)));
</script>

<button onclick={() => log(() => 'ret ' + setContext('a', 29))}>set a 29</button>
<button onclick={() => log(() => String(hasContext('a')))}>has a</button>
