export const ops = {
	0: (o) => {
		const v = (o.x = {});
	},
	1: (o) => {
		(o.y ??= []).length;
	},
	2: (o) => {
		o.x = {};
	}
};
