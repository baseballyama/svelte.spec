<script>
	let b = $state('width: 1px');
	let x = $state('red');
	let y = $state(null);
	let z = $state('0');
	const steps = [
		() => {},
		() => { x = null; },
		() => { y = '2px'; },
		() => { b = 'color: blue; height: 1px'; },
		() => { z = '1'; },
		() => { x = 'green'; y = null; b = 'top: 5px; width: 2px'; },
		() => { x = 'blue'; },
		() => { b = ''; },
		() => { b = null; x = ''; },
		() => { x = 'red'; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p style={b} style:color={x} style:top={y} id={z}></p>
<p style="{b}; left: 9px" style:color|important={x} style:top={y}></p>
<div style:color={x}><p style={b} style:top={y}>{z}</p></div>
