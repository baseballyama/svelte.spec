<script>
	let v = $state(1);
	const steps = [
		() => {},
		() => { v = 0; },
		() => { v = 'a'; },
		() => { v = ''; },
		() => { v = []; },
		() => { v = null; },
		() => { v = {}; },
		() => { v = undefined; },
		() => { v = true; },
		() => { v = false; },
		() => { v = 'false'; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p class:on={v}></p>
<p class="k" class:on={v}></p>
<p class="on k" class:on="{v}"></p>
<p class:off={!v} class:on={v}></p>
<p {...{ id: 'x' }} class:on={v}></p>
