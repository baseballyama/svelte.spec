<script lang="ts">
	import './Inner.svelte';

	let c = $state(1);
	let ready = $state(false);
	let host: any;

	$effect(() => {
		if (!ready) return;
		host.value = c;
		console.log(`${c} ${host.shadowRoot.textContent.trim()}`);
	});
</script>

<button onclick={() => (ready = true)}>start</button>
<button onclick={() => c++}>inc</button>
<ce-t-accessor-sync-effect bind:this={host}></ce-t-accessor-sync-effect>
