<script>
	let v = $state(false);
	let t = $state('t');
	let w = $state('a  b\tc\nb');
	const steps = [
		() => {},
		() => { v = true; },
		() => { t = 'u v'; },
		() => { w = 'b'; },
		() => { v = false; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p class="  a	b
  c a " class:a={v}></p>
<p class="x{t} y-{t}z {t}" class:y-tz={v}></p>
<p class={w} class:b={v} class:d={!v}></p>
<p class={5} class:a={v}></p>
<p class={false} class:a={v}></p>
