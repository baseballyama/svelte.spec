<script>
	let v = $state('red');
	let b = $state('--s: "a;b: c"; color: blue; width: 1px');
	const steps = [
		() => {},
		() => { b = 'color: blue; --f: f(a;b); top: 1px !important; top: 2px; left: 1px; left: 2px'; },
		() => { v = null; },
		() => { b = '/* color: blue; */ width: 3px; /* ; */ color: blue; --k: 1'; },
		() => { b = 'width: 4px; color: blue !important; color: green'; v = 'green'; },
		() => { b = ' ;; width : 5px ;color:blue;'; },
		() => { b = ''; },
		() => { b = null; },
		() => { b = 'background-color: red'; v = 'gray'; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p style={b} style:color={v}></p>
<p style="{b}; height: 7px" style:--k={v} style:color={v}></p>
<p {...{ style: b }} style:color={v}></p>
