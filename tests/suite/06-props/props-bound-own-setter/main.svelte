<script>
	import { mount, unmount } from 'svelte';
	import Child from './Child.svelte';

	let own = $state(1);
	let inherited = $state(1);

	const pa = {
		get value() {
			return own;
		},
		set value(v) {
			console.log('own setter', v);
			own = v;
		}
	};

	const pb = Object.create({
		get value() {
			return inherited;
		},
		set value(v) {
			console.log('inherited setter', v);
			inherited = v;
		}
	});

	let a;
	let b;

	$effect(() => {
		const first = mount(Child, { target: a, props: pa });
		const second = mount(Child, { target: b, props: pb });
		return () => {
			unmount(first);
			unmount(second);
		};
	});
</script>

<div bind:this={a}></div>
<div bind:this={b}></div>
<output>{own} {inherited}</output>
