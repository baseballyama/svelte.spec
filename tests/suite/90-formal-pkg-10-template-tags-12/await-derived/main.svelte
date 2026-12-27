<script>
	import { state, request } from './state.svelte.js';
	import Provider from './Provider.svelte';

	let { api } = $props();
	// svelte-ignore state_referenced_locally
	api.input = ({ create, settle, write, destroy }) => {
		if (create) state.instances.push({ contexts: create, alive: true });
		else if (settle) request(settle[0]).resolve(settle[1]);
		else if (write) state[`s${write[0]}`] = write[1];
		else state.instances[destroy].alive = false;
	};
</script>

{#each state.instances as { contexts, alive }}
	<div>{#if alive}<Provider {contexts} />{/if}</div>
{/each}
