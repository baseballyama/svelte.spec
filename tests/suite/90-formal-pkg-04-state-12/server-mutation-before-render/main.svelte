<script>
	let user = $state({ name: 'a', address: { city: 'x' }, tags: ['t'] });
	let items = $state([1, 2]);
	let total = $state(0);
	let move = (x) => {
		(user.address.city = x);
		return user.tags.push(x);
	};
	let shout = (_) => {
		return (user.name = (user.name + '!'));
	};
	user.name = 'b';
	items.push(3);
	items[0] = (items[2] + 10);
	move('y');
	user.age = 7;
	total = (items[0] + items.length);
</script>

<p>{user.name} {user.address.city} {user.tags[1]} {user.age}</p>
<p>{items[0]} {items.length} {total}</p>
<p>{shout()} {user.name}</p>
