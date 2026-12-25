<script>
	let c = $state('c');
	let x = $state(true);
	let y = $state(false);
	let z = $state('0');
	const steps = [
		() => {},
		() => { x = false; },
		() => { y = true; },
		() => { c = 'a d'; },
		() => { z = '1'; },
		() => { x = true; y = false; c = 'b'; },
		() => { x = 2; },
		() => { c = 'b a'; x = false; },
		() => { c = ''; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p class={c} class:a={x} class:b={y} id={z}></p>
<p class="{c} k" class:a={x} class:b={y}></p>
<div class:a={x}><p class={c} class:b={y}>{z}</p></div>
