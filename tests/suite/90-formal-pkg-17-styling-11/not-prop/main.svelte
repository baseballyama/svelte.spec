<script>
	import Log from './Log.svelte';
	let v = $state.raw(1);
	const steps = [
		() => {}
	];
	export function step(k) {
		steps[k]();
	}
</script>
<Log --a={v} b={v} -c="1" --0="2" -d-="3" e /><Log --a="1" --b={v} /><Log /><Log a--b="1" --B="x{v}" />
