export const ops = {
	2: (items, a, b) => {
		items.includes(a);
	},
	3: (items, a, b) => {
		items.indexOf(a);
	},
	4: (items, a, b) => {
		items.lastIndexOf(b);
	},
	5: (items, a, b) => {
		items.lastIndexOf(b, 0);
	}
};
