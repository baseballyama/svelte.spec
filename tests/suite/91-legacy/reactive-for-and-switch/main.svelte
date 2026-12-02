<script>
	let n = 2;
	let squares = [];
	let label;
	$: for (let i = 0, s = []; i <= n; i += 1) {
		s.push(i * i);
		squares = s;
	}
	$: switch (n % 2) {
		case 0:
			label = 'even';
			break;
		default:
			label = 'odd';
	}
</script>

<button on:click={() => n++}>inc</button>
<p>{squares.join(',')} {label}</p>
