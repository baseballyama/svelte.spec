<script>
	let list = $state([1]);
	export const refs = () => ({ list });
	export const ops = {
	0: () => {
		console.log(list == '1');
	},
	1: () => {
		list[1] = 2;
	},
	2: () => {
		console.log(list == '1,2');
	},
	3: () => {
		console.log(list != '1');
	},
	4: () => {
		console.log(list == '3');
	},
	5: () => {
		console.log(list === '1,2');
	}
	};
</script>
