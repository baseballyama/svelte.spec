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
	$effect(() => log(() => String(hasContext('c'))));
	log(() => show(getContext('c')));
	$effect(() => log(() => show(getContext('c'))));
	log(() => String(hasContext('b')));
	$effect(() => log(() => show(getContext('c'))));
	$effect(() => log(() => show(getContext('c'))));
</script>

<button onclick={() => log(() => String(hasContext('c')))}>has c</button>
