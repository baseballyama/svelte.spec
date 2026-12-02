<script>
	import { writable } from 'svelte/store';
	const name = writable('a');
	const user = writable({ first: 'x', last: 'y' });
	let calls = 0;
	user.subscribe(() => calls++);
</script>

<input bind:value={$name} />
<input bind:value={$user.first} />
<button onclick={() => console.log(calls)}>log</button>
<output>{$name} {$user.first} {$user.last}</output>
