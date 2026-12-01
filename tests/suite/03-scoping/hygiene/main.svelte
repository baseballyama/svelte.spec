<script>
	let root = $state('r');
	let fragment = 'f';
	let text = 't';
	let node = 'n';
	let anchor = 'a';
	let props = 'p';
	let template = 'tp';
	let effect = 'e';
	let get = 'g';
	let set = 's';
	let push = 'pu';
	let pop = 'po';
	let first_child = 'fc';
	let sibling = 'sb';
	let each = 'ea';
	let index = 'i';
	let item = 'it';
	let component = 'c';
	let block = 'b';
	let render = 're';
	let renderer = 'rr';
	let payload = 'pl';
	let escape = 'es';
</script>

<button onclick={() => (root += '!')}>{root}</button>
<p>{fragment}{text}{node}{anchor}{props}{template}{effect}{get}{set}{push}{pop}{first_child}{sibling}{each}{index}{item}{component}{block}{render}{renderer}{payload}{escape}</p>
{#each [1] as x}
	<span>{root}{x}{text}</span>
{/each}
