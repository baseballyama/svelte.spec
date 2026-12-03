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
	log(() => 'keys:' + [...getAllContexts().keys()].join(','));
	log(() => show(getContext('a')));
	log(() => 'keys:' + [...getAllContexts().keys()].join(','));
	$effect(() => log(() => 'ret ' + setContext('c', 41)));
</script>

<button onclick={() => log(() => 'ret ' + setContext('b', 37))}>set b 37</button>
<button onclick={() => log(() => show(getContext('b')))}>get b</button>
<button onclick={() => log(() => 'keys:' + [...getAllContexts().keys()].join(','))}>all</button>
<button onclick={() => log(() => 'keys:' + [...getAllContexts().keys()].join(','))}>all</button>
