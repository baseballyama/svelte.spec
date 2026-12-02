<script>
	import { fork } from 'svelte';

	let x = $state(0);
	let f1, f2;
</script>

<button onclick={() => (f1 = fork(() => (x = 1)))}>fork 1</button>
<button onclick={() => (f2 = fork(() => (x = 2)))}>fork 2</button>
<button onclick={() => (x = 3)}>update</button>
<button onclick={() => {
	f1.commit().then(() => console.log('f1 resolved'), (e) => console.log('f1 rejected'));
	f2.commit().then(() => console.log('f2 resolved'), (e) => console.log('f2 rejected'));
}}>commit</button>

<p>{x}</p>
