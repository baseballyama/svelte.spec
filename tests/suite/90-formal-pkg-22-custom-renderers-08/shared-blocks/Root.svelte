<script>
	import Five from './Five.svelte';
	import Four from './Four.svelte';
	import One from './One.svelte';
	import Three from './Three.svelte';
	import Two from './Two.svelte';
	import { state } from './state.svelte.js';
	import { see } from './shared.js';
	$effect(() => {
		state.version;
		see();
	});
</script>
{#if state.b}<p><One /></p>{/if}<div><p><Two /></p>{#if state.c}<Three />{:else}<u><Four /></u>{/if}</div><Five />
