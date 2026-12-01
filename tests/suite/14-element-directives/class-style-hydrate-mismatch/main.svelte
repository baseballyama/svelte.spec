<script>
	// In hydrate mode this script runs twice: once for the server render, then for hydration.
	// The flag alternates, so the server and the client see different values.
	const client = !!globalThis.__class_style_hydrate_mismatch;
	globalThis.__class_style_hydrate_mismatch = !client;
	console.log(client ? "client" : "server");
</script>

<div class="x" class:client class:server={!client} style="left: 1px" style:color={client ? 'red' : 'blue'}></div>
<p class:client class:server={!client} style:top={client ? '1px' : null} style:bottom={client ? null : '2px'}></p>
