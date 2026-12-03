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
	log(() => show(getContext('c')));
	log(() => show(getContext('a')));
	$effect(() => log(() => show(getContext('b'))));
	log(() => show(getContext('a')));
	log(() => show(getContext('c')));
	$effect(() => log(() => String(hasContext('c'))));
</script>

<button onclick={() => log(() => 'keys:' + [...getAllContexts().keys()].join(','))}>all</button>
